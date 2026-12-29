(* BSIM7_4731.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4731) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=95919008873 ops=55979787 p=12 *)
Lemma bsim_4731_00 : halts (TM_from_str "1RB---_1LC1LB_0RA0LD_1LE1RD_0RD1LF_1LE0RG_1LA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 55979803). vm_cast_no_check (eq_refl (Some true)). Qed.
