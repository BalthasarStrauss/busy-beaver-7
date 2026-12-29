(* BSIM7_14352.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14352) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46540524219 ops=24105326 p=12 *)
Lemma bsim_14352_00 : halts (TM_from_str "1RB0LD_1RC---_0RD0RG_1LE0RF_0LA1LD_1RD0LB_1LA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24105342). vm_cast_no_check (eq_refl (Some true)). Qed.
