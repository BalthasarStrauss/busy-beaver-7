(* BSIM7_8428.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8428) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75435279569 ops=39747102 p=12 *)
Lemma bsim_8428_00 : halts (TM_from_str "1RB1RG_1RC1LF_1LD0RE_---1LC_1RG1LF_0LE1RC_1RA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39747118). vm_cast_no_check (eq_refl (Some true)). Qed.
