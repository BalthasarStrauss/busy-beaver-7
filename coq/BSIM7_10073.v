(* BSIM7_10073.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10073) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=1914496173590 ops=21993456 p=12 *)
Lemma bsim_10073_00 : ~ halts (TM_from_str "1RB0LE_0RC0RA_1LD1RF_1LE0LG_1LA0LD_1RF0RA_0LB---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 21993472). vm_cast_no_check (eq_refl (Some false)). Qed.
