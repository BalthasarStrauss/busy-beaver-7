(* BSIM7_1884.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1884) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1953128322267 ops=7161265 p=12 *)
Lemma bsim_1884_00 : halts (TM_from_str "1RB1LG_1RC---_1RD1RG_1LE1RF_1RG1LD_0RA0LE_0RC1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 7161281). vm_cast_no_check (eq_refl (Some true)). Qed.
