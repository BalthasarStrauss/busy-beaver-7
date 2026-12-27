(* BSIM7_4676.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4676) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27854242839686 ops=26192666 p=12 *)
Lemma bsim_4676_00 : halts (TM_from_str "1RB0RB_0RC0LF_1LD1RA_0LD1LE_0LA0LG_---1LG_0LD0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26192682). vm_cast_no_check (eq_refl (Some true)). Qed.
