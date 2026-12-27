(* BSIM7_4197.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4197) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91178906407072 ops=25632281 p=7 *)
Lemma bsim_4197_00 : halts (TM_from_str "1RB1RA_1LC1RG_---0LD_0LE1RB_1RD0LF_1LG1LC_1LA0RG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 25632297). vm_cast_no_check (eq_refl (Some true)). Qed.
