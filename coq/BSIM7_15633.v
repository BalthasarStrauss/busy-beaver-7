(* BSIM7_15633.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15633) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50202284675 ops=26928456 p=12 *)
Lemma bsim_15633_00 : halts (TM_from_str "1RB1LC_0LC1RG_1LF1RD_1LE0RC_1LC1LD_1LA0LD_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26928472). vm_cast_no_check (eq_refl (Some true)). Qed.
