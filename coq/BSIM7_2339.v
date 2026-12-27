(* BSIM7_2339.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2339) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=256142660186 ops=32630253 p=4 *)
Lemma bsim_2339_00 : halts (TM_from_str "1RB0LD_1RC1RG_1LD0RE_0LF0LC_1RC1RB_1LA0RC_1RD---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 32630269). vm_cast_no_check (eq_refl (Some true)). Qed.
