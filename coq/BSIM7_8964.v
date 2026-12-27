(* BSIM7_8964.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8964) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90131619882958 ops=41217984 p=10 *)
Lemma bsim_8964_00 : halts (TM_from_str "1RB1RA_0RC0LA_1LD1RE_1LE0LD_1RG0RF_---0LC_1RA0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 41218000). vm_cast_no_check (eq_refl (Some true)). Qed.
