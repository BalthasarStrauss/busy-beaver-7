(* BSIM7_7121.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7121) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14107394121 ops=264744031 p=12 *)
Lemma bsim_7121_00 : halts (TM_from_str "1RB0LA_1RC0RG_0RD1RA_1LE0RF_1LA---_1LB1RA_0LD0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 264744047). vm_cast_no_check (eq_refl (Some true)). Qed.
