(* BSIM7_2781.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2781) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123791681562879 ops=34887917 p=12 *)
Lemma bsim_2781_00 : halts (TM_from_str "1RB1RF_1RC1LE_1LD1LD_0RA0LE_1RF0LB_1RD1RG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34887933). vm_cast_no_check (eq_refl (Some true)). Qed.
