(* BSIM7_13221.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13221) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50400829479857 ops=34563458 p=12 *)
Lemma bsim_13221_00 : halts (TM_from_str "1RB1LE_1LC0RF_1LD0LC_0RE0LC_1RG0RF_1LE0RD_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34563474). vm_cast_no_check (eq_refl (Some true)). Qed.
