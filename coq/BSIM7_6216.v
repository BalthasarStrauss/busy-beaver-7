(* BSIM7_6216.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6216) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=211106391917957 ops=37815287 p=12 *)
Lemma bsim_6216_00 : halts (TM_from_str "1RB0RG_1LC1RA_---0LD_0LE0LC_1LF1RE_1LA1LF_1RF1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37815303). vm_cast_no_check (eq_refl (Some true)). Qed.
