(* BSIM7_11638.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11638) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=281475186444636 ops=43481231 p=8 *)
Lemma bsim_11638_00 : halts (TM_from_str "1RB1LF_1LC0RE_0RB0LD_1LA0LG_1RB0LG_1LG---_1RC0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 43481247). vm_cast_no_check (eq_refl (Some true)). Qed.
