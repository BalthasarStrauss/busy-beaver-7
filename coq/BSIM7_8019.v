(* BSIM7_8019.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8019) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52903703026866 ops=24636504 p=12 *)
Lemma bsim_8019_00 : halts (TM_from_str "1RB0RE_0RC0RB_1LD1LA_1LE1LC_0LG0LF_0LC---_1LA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24636520). vm_cast_no_check (eq_refl (Some true)). Qed.
