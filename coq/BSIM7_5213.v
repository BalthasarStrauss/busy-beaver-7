(* BSIM7_5213.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5213) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70587728075645 ops=22372666 p=8 *)
Lemma bsim_5213_00 : halts (TM_from_str "1RB0LD_1RC0LE_1LA1RF_---1LE_1RB1LB_1LF0RG_0RB1RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 22372682). vm_cast_no_check (eq_refl (Some true)). Qed.
