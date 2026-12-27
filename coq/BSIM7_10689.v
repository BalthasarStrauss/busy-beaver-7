(* BSIM7_10689.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10689) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104097974043802 ops=43093300 p=10 *)
Lemma bsim_10689_00 : halts (TM_from_str "1RB1RE_0LC---_1RG1LD_1LE0LG_0RF1RC_1RA1LF_1LE0LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 43093316). vm_cast_no_check (eq_refl (Some true)). Qed.
