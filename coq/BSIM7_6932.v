(* BSIM7_6932.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6932) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26202900843692 ops=20487025 p=8 *)
Lemma bsim_6932_00 : halts (TM_from_str "1RB0LE_1LC1RE_0RE1LD_1LB1LA_1RG1LF_0RA0LA_0RA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20487041). vm_cast_no_check (eq_refl (Some true)). Qed.
