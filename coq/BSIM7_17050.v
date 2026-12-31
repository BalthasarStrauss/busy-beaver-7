(* BSIM7_17050.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17050) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44410451098341 ops=20221551 p=12 *)
Lemma bsim_17050_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LE0LD_1LC1RA_0LF0LE_1RG1LA_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20221567). vm_cast_no_check (eq_refl (Some true)). Qed.
