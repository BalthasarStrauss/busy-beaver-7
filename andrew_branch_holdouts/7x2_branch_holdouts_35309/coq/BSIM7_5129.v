(* BSIM7_5129.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5129) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=395638634287620 ops=78822120 p=12 *)
Lemma bsim_5129_00 : halts (TM_from_str "1RB1RE_1RC0LF_1LD0LA_1LE0LD_0RA1RG_---1LD_1RF1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 78822136). vm_cast_no_check (eq_refl (Some true)). Qed.
