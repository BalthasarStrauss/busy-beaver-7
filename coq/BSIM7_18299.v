(* BSIM7_18299.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18299) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=157185989217652 ops=22525588 p=12 *)
Lemma bsim_18299_00 : halts (TM_from_str "1RB0LD_1LC1RD_---0RB_1LE1LC_1LF1LE_0LG1LA_0RA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22525604). vm_cast_no_check (eq_refl (Some true)). Qed.
