(* BSIM7_18111.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18111) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44200347579 ops=20772399 p=12 *)
Lemma bsim_18111_00 : halts (TM_from_str "1RB1RF_1LC1LG_0LD0LB_1RE1RB_1LA1RE_1LD0RA_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20772415). vm_cast_no_check (eq_refl (Some true)). Qed.
