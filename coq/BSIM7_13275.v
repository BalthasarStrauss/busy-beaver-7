(* BSIM7_13275.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13275) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=360896229172246 ops=41048237 p=9 *)
Lemma bsim_13275_00 : halts (TM_from_str "1RB0RD_1LC1RE_1RF0LD_0RE0LC_1RA0RG_1LB---_1LB1RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 41048253). vm_cast_no_check (eq_refl (Some true)). Qed.
