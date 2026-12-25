(* BSIM7_1204.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1204) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39963925890 ops=21218910 p=12 *)
Lemma bsim_1204_00 : halts (TM_from_str "1RB1RC_0LC1RF_0RA1LD_1LC0LE_1LA0RE_1RG1LG_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21218926). vm_cast_no_check (eq_refl (Some true)). Qed.
