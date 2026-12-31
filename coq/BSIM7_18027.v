(* BSIM7_18027.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18027) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25189988719647 ops=20622138 p=12 *)
Lemma bsim_18027_00 : halts (TM_from_str "1RB1RG_0RC1LD_1LD0LA_0LE0RE_1RF0LB_1RD0RA_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20622154). vm_cast_no_check (eq_refl (Some true)). Qed.
