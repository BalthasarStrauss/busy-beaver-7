(* BSIM7_2517.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2517) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76408803066236 ops=34614148 p=12 *)
Lemma bsim_2517_00 : halts (TM_from_str "1RB0RA_1LC0LE_1RD1LB_1LG1RE_---0RF_1RA0LC_0LF1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34614164). vm_cast_no_check (eq_refl (Some true)). Qed.
