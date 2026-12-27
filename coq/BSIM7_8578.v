(* BSIM7_8578.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8578) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13886937773249 ops=27856990 p=6 *)
Lemma bsim_8578_00 : halts (TM_from_str "1RB1RA_1LC0RA_0LE1LD_1LE0LF_1RF0LG_1RF0LA_---0LB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 27857006). vm_cast_no_check (eq_refl (Some true)). Qed.
