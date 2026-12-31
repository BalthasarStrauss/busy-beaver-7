(* BSIM7_16288.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16288) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45223175916159 ops=21110242 p=12 *)
Lemma bsim_16288_00 : halts (TM_from_str "1RB0LF_1LC1RE_1LE1LD_0LB1RD_1LA0RE_---0LG_0RA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21110258). vm_cast_no_check (eq_refl (Some true)). Qed.
