(* BSIM7_10541.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10541) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2326815183578 ops=21106787 p=12 *)
Lemma bsim_10541_00 : halts (TM_from_str "1RB1LG_0RC1RE_0LD1RF_1LE0LD_0LF1LC_1LA0RA_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21106803). vm_cast_no_check (eq_refl (Some true)). Qed.
