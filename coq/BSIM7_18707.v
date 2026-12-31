(* BSIM7_18707.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18707) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27763653751700 ops=24337564 p=8 *)
Lemma bsim_18707_00 : halts (TM_from_str "1RB---_1RC0LE_1LD1RD_1RE0RD_1RF1RA_1LG0LF_0RE0LG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24337580). vm_cast_no_check (eq_refl (Some true)). Qed.
