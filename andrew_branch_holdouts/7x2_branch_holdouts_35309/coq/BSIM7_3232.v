(* BSIM7_3232.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3232) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55586182410890 ops=28661172 p=12 *)
Lemma bsim_3232_00 : halts (TM_from_str "1RB0LC_0RC1RG_1RD0LA_1LE1RF_1LF0LE_0RC0RA_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28661188). vm_cast_no_check (eq_refl (Some true)). Qed.
