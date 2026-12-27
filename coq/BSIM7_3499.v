(* BSIM7_3499.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3499) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36388060920103 ops=24772091 p=12 *)
Lemma bsim_3499_00 : halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA1LD_1RF0RF_0RG0LC_1RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24772107). vm_cast_no_check (eq_refl (Some true)). Qed.
