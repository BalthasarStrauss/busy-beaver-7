(* BSIM7_10344.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10344) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43741530743368 ops=44072668 p=9 *)
Lemma bsim_10344_00 : halts (TM_from_str "1RB---_1LC1RF_1RD1LD_0LB1RE_0LF0LE_0RG0RA_0LE0RC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 44072684). vm_cast_no_check (eq_refl (Some true)). Qed.
