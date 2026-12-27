(* BSIM7_2976.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2976) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36143184404 ops=26433871 p=12 *)
Lemma bsim_2976_00 : halts (TM_from_str "1RB1LF_1LC1RB_0LE1RD_0RA0RC_1LE0LF_1LA0RG_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26433887). vm_cast_no_check (eq_refl (Some true)). Qed.
