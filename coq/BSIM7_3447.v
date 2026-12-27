(* BSIM7_3447.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3447) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32488326574586 ops=39285764 p=12 *)
Lemma bsim_3447_00 : halts (TM_from_str "1RB0LG_0RC0RA_1LD0RF_1LE1LA_0LA1LD_---1LA_1RA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39285780). vm_cast_no_check (eq_refl (Some true)). Qed.
