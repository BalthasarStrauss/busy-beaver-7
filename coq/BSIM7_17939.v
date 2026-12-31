(* BSIM7_17939.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17939) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43186788409 ops=21075994 p=12 *)
Lemma bsim_17939_00 : halts (TM_from_str "1RB1LE_1LC0LF_---0RD_1LA1RD_1LA0LB_1RF1RG_1LB1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076010). vm_cast_no_check (eq_refl (Some true)). Qed.
