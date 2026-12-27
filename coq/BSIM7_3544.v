(* BSIM7_3544.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3544) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57757988660 ops=30417335 p=8 *)
Lemma bsim_3544_00 : halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1LE0LA_1RD1LD_1RE0LB_0LB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 30417351). vm_cast_no_check (eq_refl (Some true)). Qed.
