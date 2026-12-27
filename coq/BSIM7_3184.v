(* BSIM7_3184.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3184) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20949082469 ops=21727922 p=12 *)
Lemma bsim_3184_00 : halts (TM_from_str "1RB0LE_1LC1RA_---1LD_0LE0LG_1RF1LA_0RA0RF_1LE1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21727938). vm_cast_no_check (eq_refl (Some true)). Qed.
