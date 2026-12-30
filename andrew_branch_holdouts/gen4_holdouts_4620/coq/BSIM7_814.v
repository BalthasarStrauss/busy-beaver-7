(* BSIM7_814.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 814) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140840474300 ops=2143501098 p=12 *)
Lemma bsim_814_00 : halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0RE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2143501114). vm_cast_no_check (eq_refl (Some true)). Qed.
