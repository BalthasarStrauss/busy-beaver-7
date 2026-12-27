(* BSIM7_4600.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4600) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54391463510 ops=31119424 p=12 *)
Lemma bsim_4600_00 : halts (TM_from_str "1RB0LE_1LC1RF_1RD1LC_---0RE_0RC1LA_1RG1LG_1RA1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31119440). vm_cast_no_check (eq_refl (Some true)). Qed.
