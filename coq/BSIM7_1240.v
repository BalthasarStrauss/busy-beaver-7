(* BSIM7_1240.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1240) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27131101436753 ops=22307804 p=12 *)
Lemma bsim_1240_00 : halts (TM_from_str "1RB1LE_1RC0LG_1LD0RF_---0LA_0LA1RD_1RB1RG_0RE1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22307820). vm_cast_no_check (eq_refl (Some true)). Qed.
