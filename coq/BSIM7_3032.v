(* BSIM7_3032.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3032) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45429697974772 ops=33928350 p=12 *)
Lemma bsim_3032_00 : halts (TM_from_str "1RB1RA_1LC0RA_1LG1LD_1LE0LB_1RA0LF_0LD0RF_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33928366). vm_cast_no_check (eq_refl (Some true)). Qed.
