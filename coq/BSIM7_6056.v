(* BSIM7_6056.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6056) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=94355875709 ops=37346891 p=12 *)
Lemma bsim_6056_00 : halts (TM_from_str "1RB1LF_0LC1RB_1LE1RD_0RC0LG_1LA1LC_0LE1LD_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37346907). vm_cast_no_check (eq_refl (Some true)). Qed.
