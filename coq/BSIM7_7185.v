(* BSIM7_7185.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7185) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=164338685853725 ops=32882759 p=12 *)
Lemma bsim_7185_00 : halts (TM_from_str "1RB0RE_1LC---_1LD0LC_1LE0LA_0RF1RG_1LG1RA_1LC0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32882775). vm_cast_no_check (eq_refl (Some true)). Qed.
