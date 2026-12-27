(* BSIM7_10101.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10101) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65769729764 ops=26307712 p=12 *)
Lemma bsim_10101_00 : halts (TM_from_str "1RB0RG_0LC---_1RD1LC_1RF0LE_1LG1LD_1RG0LG_1RA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26307728). vm_cast_no_check (eq_refl (Some true)). Qed.
