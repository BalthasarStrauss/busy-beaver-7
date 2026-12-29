(* BSIM7_11557.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11557) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3161893986350 ops=29700425 p=8 *)
Lemma bsim_11557_00 : halts (TM_from_str "1RB0LC_0RC0RA_1LD0RE_1LA0LD_0RF0LC_1LA1RG_0LE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 29700441). vm_cast_no_check (eq_refl (Some true)). Qed.
