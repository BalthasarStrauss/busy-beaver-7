(* BSIM7_5315.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5315) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=284249829822159 ops=34058375 p=10 *)
Lemma bsim_5315_00 : halts (TM_from_str "1RB1RA_0RC0RE_0RD1RG_1LD1LE_1LF1RB_1RA1LC_---0LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34058391). vm_cast_no_check (eq_refl (Some true)). Qed.
