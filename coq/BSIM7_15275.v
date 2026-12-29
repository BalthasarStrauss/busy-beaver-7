(* BSIM7_15275.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15275) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78678552071 ops=26358950 p=12 *)
Lemma bsim_15275_00 : halts (TM_from_str "1RB1LB_0LC0RA_---1LD_1RE0LG_0LF1RD_0LA1LF_1LA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26358966). vm_cast_no_check (eq_refl (Some true)). Qed.
