(* BSIM7_12328.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12328) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47452850214 ops=28660394 p=10 *)
Lemma bsim_12328_00 : halts (TM_from_str "1RB1LC_0LA0RF_1RD1LB_1RA0LE_1RC0LE_0RG1LC_0RD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 28660410). vm_cast_no_check (eq_refl (Some true)). Qed.
