(* BSIM7_1028.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1028) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1310654387315693 ops=77610275 p=12 *)
Lemma bsim_1028_00 : halts (TM_from_str "1RB1RA_0RC0LF_0LD0RF_1LE0LF_1RF0LE_1RA1RG_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 77610291). vm_cast_no_check (eq_refl (Some true)). Qed.
