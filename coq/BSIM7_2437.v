(* BSIM7_2437.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2437) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65219148528666 ops=33655869 p=12 *)
Lemma bsim_2437_00 : halts (TM_from_str "1RB1RA_1LC0RA_0LG1LD_0LE0LC_0RF1LE_0RF1LA_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33655885). vm_cast_no_check (eq_refl (Some true)). Qed.
