(* BSIM7_7149.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7149) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119155214964203 ops=27732224 p=12 *)
Lemma bsim_7149_00 : halts (TM_from_str "1RB0LA_1LC---_1LD1LC_1RD0LE_0LA1LF_1RG1LB_0RE0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27732240). vm_cast_no_check (eq_refl (Some true)). Qed.
