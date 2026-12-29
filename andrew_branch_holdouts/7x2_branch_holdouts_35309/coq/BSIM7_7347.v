(* BSIM7_7347.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7347) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3182575520211766 ops=281208710 p=12 *)
Lemma bsim_7347_00 : halts (TM_from_str "1RB0LB_1LC0RE_0LC0LD_1LA1LF_1RA0RG_0LC---_1LA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 281208726). vm_cast_no_check (eq_refl (Some true)). Qed.
