(* BSIM7_16893.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16893) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4425079399972 ops=23339654 p=12 *)
Lemma bsim_16893_00 : halts (TM_from_str "1RB0RE_1LC1RE_---1LD_1LE0RF_1RA0LD_0RC0LG_1LF1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23339670). vm_cast_no_check (eq_refl (Some true)). Qed.
