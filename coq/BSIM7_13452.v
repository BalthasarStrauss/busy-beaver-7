(* BSIM7_13452.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13452) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=131972627157833 ops=41253399 p=12 *)
Lemma bsim_13452_00 : halts (TM_from_str "1RB0LF_0RC0RF_1LD1RB_1LE1LB_1LA0LD_1RG0RC_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41253415). vm_cast_no_check (eq_refl (Some true)). Qed.
