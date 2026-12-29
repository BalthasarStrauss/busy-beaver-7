(* BSIM7_14392.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14392) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38943923953 ops=25078817 p=12 *)
Lemma bsim_14392_00 : halts (TM_from_str "1RB0LE_1LC1RA_0LB0LD_1RA0RE_1LF1LA_1RG0RB_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25078833). vm_cast_no_check (eq_refl (Some true)). Qed.
