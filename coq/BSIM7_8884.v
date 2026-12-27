(* BSIM7_8884.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8884) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=32488061953742 ops=40927747 p=12 *)
Lemma bsim_8884_00 : ~ halts (TM_from_str "1RB1RE_0RC---_1LD0RF_0LE1RG_1RB0LC_1RF0RA_1LC0LG") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 40927763). vm_cast_no_check (eq_refl (Some false)). Qed.
