(* BSIM7_3871.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3871) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25538611233533 ops=32743829 p=12 *)
Lemma bsim_3871_00 : halts (TM_from_str "1RB0RE_1LC1LF_1LG1LD_1LE1LC_1LA1RA_1LD1RE_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32743845). vm_cast_no_check (eq_refl (Some true)). Qed.
