(* BSIM7_10169.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10169) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45516785603139 ops=36624060 p=12 *)
Lemma bsim_10169_00 : halts (TM_from_str "1RB1LE_1RC1LF_1RD0LD_1LE0RB_0LE0LA_0RG0RF_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36624076). vm_cast_no_check (eq_refl (Some true)). Qed.
