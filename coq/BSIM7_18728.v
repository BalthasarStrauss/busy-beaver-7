(* BSIM7_18728.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18728) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9024982929244 ops=24478055 p=5 *)
Lemma bsim_18728_00 : halts (TM_from_str "1RB1RF_1LC---_1LE0LD_0LE0RG_1LF1LC_0RG1RA_1RD1RA") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 24478071). vm_cast_no_check (eq_refl (Some true)). Qed.
