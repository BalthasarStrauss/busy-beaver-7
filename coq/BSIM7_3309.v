(* BSIM7_3309.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3309) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=98775129083707 ops=38004895 p=12 *)
Lemma bsim_3309_00 : halts (TM_from_str "1RB0LA_1LC1RD_1LF1LA_---1RE_0RB1RG_1RD1LE_1RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38004911). vm_cast_no_check (eq_refl (Some true)). Qed.
