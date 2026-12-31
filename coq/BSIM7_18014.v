(* BSIM7_18014.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18014) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38663432777 ops=20382758 p=12 *)
Lemma bsim_18014_00 : halts (TM_from_str "1RB0RC_0LC1RA_0LD1LC_1LE1LA_1RF1RG_0RA0RE_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20382774). vm_cast_no_check (eq_refl (Some true)). Qed.
