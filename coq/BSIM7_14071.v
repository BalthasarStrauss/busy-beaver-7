(* BSIM7_14071.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14071) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=106925272374925 ops=23143897 p=8 *)
Lemma bsim_14071_00 : halts (TM_from_str "1RB0LE_1LC0LA_---1LD_1LA0LB_1RF1LE_1RA1RG_1LE0RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23143913). vm_cast_no_check (eq_refl (Some true)). Qed.
